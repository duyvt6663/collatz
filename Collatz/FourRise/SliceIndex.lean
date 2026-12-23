import Collatz.FourRise.SliceBits
import Collatz.FourRise.Verify

namespace Collatz.FourRise.Slice

variable {t : Data} {N B k P r g S C Z W f x : ℕ}

def Allowed (k : ℕ) (u : ℕ → ℕ) (C : ℕ) : Prop :=
  C = 0 ∨ ∃ b e, 14 ≤ b ∧ b < k ∧ 0 < e ∧ e ≤ k-b ∧ C = tailKey k (u b) e

theorem Allowed.key {u : ℕ → ℕ} (h : Allowed k u C) : Key k u C := by
  rcases h with h|⟨b,e,hb,hk,he,hl,hc⟩
  · exact Or.inl h
  · exact Or.inr ⟨b,e,by omega,hk,he,hl,hc⟩

theorem byKey_at {test : ℕ → ℕ → Bool} (ok : Done (byKey t P k test) 0 (k-13))
    (hk : 14 ≤ k) (hc : Allowed k (t.get P) C) : ∃ tag, test tag C = true := by
  rcases hc with rfl | ⟨b,e,hb,hk',he,hle,rfl⟩
  · exact ⟨0, ok 0 (by omega) (by omega)⟩
  have ht := ok (b-13) (by omega) (by omega)
  have hne : Nat.beq (b-13) 0 = false := Bool.eq_false_iff.mpr fun h => by
    have := Nat.eq_of_beq_eq_true h
    omega
  simp only [byKey, hne, cond_false, Nat.sub_add_cancel (show 13 ≤ b by omega)] at ht
  have hi := every_at ht (i := e-1) (by omega)
  rw [Nat.sub_add_cancel he] at hi
  exact ⟨_,hi⟩

private theorem carry {a y : ℕ} (hy : y < 2^r) :
    (a+y)/2^r = a/2^r ∨ (a+y)/2^r = a/2^r+1 := by
  have hd := Nat.mod_add_div a (2^r)
  have hr := Nat.mod_lt a (Nat.pow_pos (show 0 < (2:ℕ) by decide) (n := r))
  have hlo : a/2^r ≤ (a+y)/2^r := Nat.div_le_div_right (Nat.le_add_right _ _)
  have hhi : (a+y)/2^r < a/2^r+2 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [Nat.mul_comm, Nat.mul_add, Nat.mul_two]
    omega
  omega

theorem packed {tag : ℕ} (h : checkCode t P (2^k) r (2^(k-r)) tag C = true) (hc : Key k (t.get P) C)
    (hr : r ≤ k) {x : ℕ} (hx : x < 2^N) (hs : N ≤ r+f)
    (hj : x + 2^f*C ≡ Z+2^f*W [MOD 2^f*2^k]) :
    t.contains 20 (((Z >>> f) + W) >>> r &&& (2^(k-r)-1)) tag = true := by
  simp only [checkCode, valB_eq, Bool.and_eq_true] at h
  have key := h.2
  have hlow : x/2^f < 2^r := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [← pow_add]
    exact hx.trans_le (Nat.pow_le_pow_right (by decide) hs)
  have hl : (Z/2^f+W) % 2^k = (C+x/2^f) % 2^k := by
    have hh := congrArg (fun v => v / 2^f) (show _ % (2^f * 2^k) = _ from hj.symm)
    simp only [Nat.mod_mul_right_div_self,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (show 0 < (2:ℕ) by decide))] at hh
    rw [Nat.add_comm C]
    exact hh
  have he : ((Z / 2^f + W) / 2^r) % 2^(k-r) =
      ((C+x/2^f) / 2^r) % 2^(k-r) := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (C+x/2^f),
        ← pow_add, Nat.add_sub_of_le hr, hl]
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, he]
  have hc' : C/2^r < 2^(k-r) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [← pow_add, Nat.sub_add_cancel hr]
    exact hc.bound
  rcases carry (a := C) hlow with hn | hn
  · rw [hn, Nat.mod_eq_of_lt hc']
    have hh := key.1
    change t.contains 20 (C >>> r) tag = true at hh
    rwa [Nat.shiftRight_eq_div_pow] at hh
  rw [hn]
  have hh := key.2
  change t.contains 20 ((C >>> r + 1) % 2^(k-r)) tag = true at hh
  rwa [Nat.shiftRight_eq_div_pow] at hh

theorem probe_at (ok : Done (codeRow t P (B+2) r) 0 (B+2-13))
    (hb : 14 ≤ B+2) (hc : Allowed (B+2) (t.get P) C)
    (hr : r ≤ B+2) (hn : N ≤ B+2) (hx : x < 2^N) (hs : N ≤ r+f)
    (hj : x + 2^f*C ≡ Z+2^f*W [MOD 2^f*2^(B+2)])
    (hp : probeCode t N B P r (2^(B+2-r)-1) Z W f = true) :
    steps 4 x ≤ B := by
  obtain ⟨tag, htag⟩ := byKey_at ok hb hc
  have hh := packed htag hc.key hr hx hs hj
  have act := hh
  simp only [Data.contains, Bool.and_eq_true] at act
  have eq := Nat.eq_of_beq_eq_true ((Bool.and_eq_true _ _).mp htag).1
  have ia : t.active (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight Z f) W) r)
      (2^(B+2-r)-1)) = true := act.1
  rw [probeCode, valB_eq, ia, Bool.not_true, Bool.false_or] at hp
  have hit := Data.run_sound hh hp
  change visit B (1 <<< N) (1 <<< (B+2)) Z W f (decode t P (1 <<< (B+2)) tag) = true at hit
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, eq] at hit
  exact visit_sound hit hc.key.bound hn hx hj

end Collatz.FourRise.Slice
