import Collatz.FourRise.Index

namespace Collatz.FourRise

variable {t : Data} {N B k P r C x Z W f : ℕ}

theorem visit_sound (ok : visit B (2^N) (2^k) Z W f C = true)
    (hc : C < 2^k) (hn : N ≤ k) (hx : x < 2^N)
    (hj : x + 2^f*C ≡ Z+2^f*W [MOD 2^f*2^k]) : steps 4 x ≤ B := by
  have hh : (Z+(W+(2^k-C)) * 2^f) % (2^k * 2^f) = x := by
    have hi := hj.symm.add_right (2^f*(2^k-C))
    rw [Nat.add_assoc x, ← Nat.mul_add (2^f) C, Nat.add_sub_of_le hc.le] at hi
    have hl : Z+2^f*W+2^f*(2^k-C) = Z+(W+(2^k-C))*2^f := by ring
    rw [hl] at hi
    have hxx : x < 2^f*2^k := hx.trans_le (by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.mul_comm (2^k)]
    unfold Nat.ModEq at hi
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hxx] at hi
    exact hi
  rw [visit] at ok
  change (Nat.ble (2^N) ((Z+((W+(2^k-C)) <<< f)) % (2^k <<< f)) ||
    replay 3 B ((Z+((W+(2^k-C)) <<< f)) % (2^k <<< f))) = true at ok
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, hh] at ok
  have hz : Nat.ble (2^N) x = false := Bool.eq_false_iff.mpr fun h =>
    (Nat.not_le_of_lt hx) (Nat.le_of_ble_eq_true h)
  rw [hz, Bool.false_or] at ok
  exact replay_sound ok

theorem probe_sound (h : checkKeys t P k r = true) (hc : Key k (t.get P) C)
    (hr : r ≤ k) (hn : N ≤ k) (hx : x < 2^N) (hs : N ≤ r+f)
    (hj : x + 2^f*C ≡ Z+2^f*W [MOD 2^f*2^k])
    (ok : probe t B k r (2^(k-r)-1) (2^N) (2^k) Z W f = true) :
    steps 4 x ≤ B := by
  have hk := lookup h hc hr hx hs hj
  have hact := hk
  simp only [Data.contains, Bool.and_eq_true] at hact
  have hi : t.active (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight Z f) W) r)
      (2^(k-r)-1)) = true := hact.1
  rw [probe, valB_eq, hi, Bool.not_true, Bool.false_or] at ok
  exact visit_sound (Data.run_sound hk ok) hc.bound hn hx hj

def Valid (t : Data) (N B r : ℕ) : Prop :=
  N < B+2 ∧ r ≤ B+2 ∧ N ≤ r+2 ∧
  checkInv t (N+(B+2)) (B+2) = true ∧ checkKeys t (N+(B+2)) (B+2) r = true

private theorem powShift (i : ℕ) : Nat.shiftLeft 1 i = 2^i := by
  change 1 <<< i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem asShift (x i : ℕ) : Nat.shiftLeft x i = 2^i * x := by
  change x <<< i = _
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

private theorem add_zero {a b : ℕ} (h : Nat.add a b = 0) : a = 0 ∧ b = 0 := by
  change a+b = 0 at h
  omega

private theorem clear_at {g : ℕ → ℕ} {i j : ℕ} (h : allClear g i = true)
    (hj : j < 8) : g (Nat.add i j) = 0 := by
  unfold allClear at h
  obtain ⟨h₁,h₂⟩ := add_zero (Nat.eq_of_beq_eq_true h)
  obtain ⟨h₃,h₄⟩ := add_zero h₁
  obtain ⟨h₅,h₆⟩ := add_zero h₂
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (add_zero h₃).1
  · exact (add_zero h₃).2
  · exact (add_zero h₄).1
  · exact (add_zero h₄).2
  · exact (add_zero h₅).1
  · exact (add_zero h₅).2
  · exact (add_zero h₆).1
  · exact (add_zero h₆).2

theorem range_at {mask bound M start j n : ℕ}
    (h : testRange t B k r mask bound M Z W start n = true) (hj : j < n) :
    probe t B k r mask bound M Z W (start+j) = true := by
  unfold testRange at h
  have ha := every_at h (i := j/8) (by change j/8 < (n+7)/8; omega)
  rw [valB_eq, Bool.or_eq_true] at ha
  have hr : j%8 < 8 := Nat.mod_lt _ (by decide)
  have hi : Nat.add (Nat.add start (Nat.mul 8 (j/8))) (j%8) = start+j := by
    change start + 8*(j/8) + j%8 = start+j
    omega
  rcases ha with hc|hp
  · have hh := clear_at hc hr
    rw [hi] at hh
    unfold possible at hh
    rw [probe, valB_eq, Data.active, hh]
    rfl
  have hh := every_at hp hr
  rwa [valB_eq, hi] at hh

private theorem row_at {a l : ℕ} (h : Region t N B r 0 (N*N)) (ha : 1 ≤ a)
    (haN : a ≤ N) (hl : l < N) :
    atIndex t N B r ((a-1)*N+l) = true ∧
    Nat.add (Nat.div ((a-1)*N+l) N) 1 = a ∧ Nat.mod ((a-1)*N+l) N = l := by
  have hn : 0 < N := by omega
  have hlim : (a-1)*N+l < N*N := by
    calc
      _ < (a-1)*N+N := Nat.add_lt_add_left hl _
      _ = a*N := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha]
      _ ≤ _ := Nat.mul_le_mul_right _ haN
  refine ⟨h _ (Nat.zero_le _) hlim, ?_, ?_⟩
  · change ((a-1)*N+l)/N+1 = a
    rw [Nat.add_comm ((a-1)*N) l, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hl, Nat.zero_add,
        Nat.sub_add_cancel ha]
  · change ((a-1)*N+l)%N = l
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]

theorem search_sound (good : Valid t N B r)
    (ok : Region t N B r 0 (N*N)) : Cap N B := by
  intro x ho hx
  obtain ⟨l, b₁, ho₂⟩ := block ho
  obtain ⟨d, b₂, ho₃⟩ := block ho₂
  obtain ⟨e, b₃, ho₄⟩ := block ho₃
  obtain ⟨h, b₄, _⟩ := block ho₄
  let a := rise x
  let c := rise (next x)
  let p := rise (next (next x))
  let q := rise (next (next (next x)))
  let k := B+2
  let P := N+k
  have hk : k ≤ P := Nat.le_add_left _ _
  obtain ⟨hlt, hr, hw, hi₁, hi₂⟩ := good
  have hn := hlt.le
  have tab := checkInv_sound hi₁
  have haN : a ≤ N := by
    have ha : 2^a ≤ x+1 := Nat.le_of_dvd (by omega) b₁.div
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (ha.trans hx)
  have ha : a < k := haN.trans_lt hlt
  have ha₁ : 1 ≤ a := b₁.up
  by_cases h₁ : N ≤ a+l
  · obtain ⟨oa, eq₁, eq₂⟩ := row_at ok ha₁ haN (l := 0) (by omega)
    simp only [atIndex, valB_eq, powShift, cell, eq₁, eq₂] at oa
    have he := tab.endOne hk hn hx b₁ ha h₁
    rw [he]
    exact replay_sound oa
  obtain ⟨ol, eq₁, eq₂⟩ := row_at ok ha₁ haN (l := l) (by omega)
  have hl : Nat.beq l 0 = false := Bool.eq_false_iff.mpr fun h =>
    (Nat.ne_of_gt b₁.down) (Nat.eq_of_beq_eq_true h)
  have hs₁ : Nat.ble N (Nat.add a l) = false := Bool.eq_false_iff.mpr fun h =>
    h₁ (Nat.le_of_ble_eq_true h)
  simp only [atIndex, valB_eq, powShift, cell, eq₁, eq₂, hl, cond_false, hs₁, Bool.false_or] at ol
  simp only [withFall, Bool.and_eq_true, asShift] at ol
  by_cases h₂ : N ≤ a+l+c
  · have he := tab.endLow hk hn hx b₁ b₂ ha h₂
    rw [he]
    exact replay_sound ol.1
  have oc := every_at ol.2 (i := c-1)
    (by change c-1 < N-(a+l+1); have : 0 < c := b₂.up; omega)
  rw [Nat.sub_add_cancel (show 1 ≤ c from b₂.up)] at oc
  simp only [withSecond, valB_eq, Bool.and_eq_true, asShift] at oc
  have hsk : a+c < k := by unfold k; omega
  by_cases h₃ : N ≤ a+c+(l+d)
  · have he := tab.endBase hk hn hx b₁ b₂ hsk h₃
    rw [he]
    exact replay_sound oc.1
  have ofall := range_at oc.2 (j := d-1)
    (by change d-1 < N-(a+c)-(l+1); have := b₂.down; omega)
  rw [show Nat.add l 1 + (d-1) = l+d by
    change l+1+(d-1)=l+d; have := b₂.down; omega] at ofall
  by_cases enough : steps 4 x ≤ B
  · exact enough
  have many : k ≤ a+c+p+q+1 := by
    change ¬ a+(c+(p+(q+0))) ≤ B at enough
    unfold k
    omega
  obtain ⟨C, hc, hj⟩ := tab.join (N := N) (by omega) b₁ b₂ b₃ b₄ hsk (by omega) many
  have hs : N ≤ r+(l+d) := by have := b₁.down; have := b₂.down; omega
  exact probe_sound hi₂ hc hr hn hx hs hj ofall

end Collatz.FourRise
